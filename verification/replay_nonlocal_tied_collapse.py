#!/usr/bin/env python3
"""Deterministic stdlib-only exact verification: Nonlocal Multi-Seam Fibers & Tied-Library Collapse."""

from __future__ import annotations

import itertools
import random

from multiseam_common import (
    alt_mats,
    dense_weyl_chart,
    eval_anf,
    gen_Gt,
    hadamard_S_mat,
    low_weight_masks,
    mat_transpose,
    matmul_f2,
    matmul_int,
    moebius_from_ball,
    phase_gate_mat,
    pm1,
    poppar,
    rank_f2,
    rm_dim,
    solve_left_inverse_f2,
    symp_H,
    symp_U,
)


def main() -> None:
    rng = random.Random(2026120903)

    # 1. Untied s=3 full-layer nonlocal indices at q=2,3,4
    expected_s3_full = {2: 3, 3: 15, 4: 162}
    for q in (2, 3, 4):
        alts = alt_mats(q)
        Hq = symp_H(set(range(q)), q)
        left_map: dict[tuple, int] = {}
        for M0, M1 in itertools.product(alts, repeat=2):
            L = matmul_f2(symp_U(M0, q), matmul_f2(Hq, matmul_f2(symp_U(M1, q), Hq)))
            t = tuple(tuple(r) for r in L)
            left_map[t] = left_map.get(t, 0) + 1
        cnt = 0
        for M2, M3 in itertools.product(alts, repeat=2):
            R = matmul_f2(Hq, matmul_f2(symp_U(M3, q), matmul_f2(Hq, symp_U(M2, q))))
            cnt += left_map.get(tuple(tuple(r) for r in R), 0)
        assert cnt == expected_s3_full[q]

    # Single-wire s=3, S={0} at q=3 around all arbitrary (M1, M2) in Alt_3^2
    q3 = 3
    alts3 = alt_mats(q3)
    H0_3 = symp_H({0}, q3)
    loc_quad_3 = (1 << 1) ** 3
    pred_idx_3 = 1 << ((3 - 1) * (3 - 1))
    left_m3: dict[tuple, int] = {}
    for M0, M1 in itertools.product(alts3, repeat=2):
        P = matmul_f2(symp_U(M0, q3), matmul_f2(H0_3, matmul_f2(symp_U(M1, q3), H0_3)))
        t = tuple(tuple(r) for r in P)
        left_m3[t] = left_m3.get(t, 0) + 1
    for M1_b, M2_b in itertools.product(alts3, repeat=2):
        tgt = matmul_f2(H0_3, matmul_f2(symp_U(M1_b, q3), matmul_f2(H0_3, matmul_f2(symp_U(M2_b, q3), H0_3))))
        cnt = 0
        for M2p, M3p in itertools.product(alts3, repeat=2):
            R = matmul_f2(symp_U(M3p, q3), matmul_f2(H0_3, symp_U(M2p, q3)))
            P = matmul_f2(tgt, R)
            cnt += left_m3.get(tuple(tuple(r) for r in P), 0)
        assert cnt == loc_quad_3 * pred_idx_3 == 128

    # [C14]/[U4] Exact all-degree single-wire s=2 nonlocal index I_nonloc(I, U1, I) = 2^{D_{t-1,q-1}-1-rank(L_{D1})}
    def anf_from_table_local(tbl: list[int], n_bits: int) -> dict[int, int]:
        a = tbl[:]
        for bi in range(n_bits):
            step = 1 << bi
            for x_i in range(1 << n_bits):
                if x_i & step:
                    a[x_i] ^= a[x_i ^ step]
        return {s: 1 for s, v in enumerate(a) if v}

    # (a) q=5, t=3, r=0, U1 = CCZ_{0,1,2} (D1 = x1 x2): exact 1,024/2,048 surviving F -> 512 nonlocal classes
    q5 = 5
    H0_5 = hadamard_S_mat({0}, q5)
    U1_ccz = phase_gate_mat(0, {0b00111: 1}, q5)
    W_base5 = matmul_int(H0_5, matmul_int(U1_ccz, H0_5))
    F1_gate = phase_gate_mat(0, {0b00111: 1}, q5)
    U1_prime_F1 = phase_gate_mat(0, {0b00111: 1, 0b00110: 1}, q5)
    assert matmul_int(F1_gate, matmul_int(H0_5, matmul_int(U1_prime_F1, matmul_int(H0_5, F1_gate)))) == W_base5

    rm2_4 = low_weight_masks(4, 2)
    assert len(rm2_4) == 11
    hi4_3 = [m for m in range(16) if m.bit_count() > 3]
    D1_ccz = {0b0011: 1}
    cols_ccz = []
    for fm in rm2_4:
        tbl_p = [eval_anf({fm: 1}, z) & eval_anf(D1_ccz, z) for z in range(16)]
        anf_p = anf_from_table_local(tbl_p, 4)
        cols_ccz.append([anf_p.get(hm, 0) for hm in hi4_3])
    rk_ccz = rank_f2([[cols_ccz[c][r] for c in range(len(rm2_4))] for r in range(len(hi4_3))])
    assert rk_ccz == 1
    surv_ccz = 0
    for fbits in range(1 << len(rm2_4)):
        F_anf = {rm2_4[i]: 1 for i in range(len(rm2_4)) if (fbits >> i) & 1}
        tbl_p = [eval_anf(F_anf, z) & eval_anf(D1_ccz, z) for z in range(16)]
        anf_p = anf_from_table_local(tbl_p, 4)
        if all(m.bit_count() <= 3 for m in anf_p):
            surv_ccz += 1
    assert surv_ccz == 1024 == (1 << (len(rm2_4) - rk_ccz))
    assert surv_ccz // 2 == 512

    # (b) Verify exact [U4] formula across q=4 (t=2, explicit 16x16 matrices) and q=5 (t=3) seeded instances
    u4_trials = 0
    for q_u4, t_u4, n_tr in [(4, 2, 12), (5, 3, 10)]:
        n_u4 = q_u4 - 1
        H0_u4 = hadamard_S_mat({0}, q_u4)
        rm_tm1 = low_weight_masks(n_u4, t_u4 - 1)
        rm_tm1_nz = [m for m in rm_tm1 if m != 0]
        hi_u4 = [m for m in range(1 << n_u4) if m.bit_count() > t_u4]
        for tr_i in range(n_tr):
            a1_u4 = rng.randrange(1 << q_u4)
            a1Z_u4 = a1_u4 >> 1
            D1_u4 = {} if tr_i == 0 else {m: 1 for m in rm_tm1 if rng.randrange(2)}
            R1_u4 = {m: 1 for m in low_weight_masks(n_u4, t_u4) if rng.randrange(2)}
            P1_u4 = {m << 1: 1 for m in R1_u4}
            for m in D1_u4:
                P1_u4[1 | (m << 1)] = 1
            U1_u4 = phase_gate_mat(a1_u4, P1_u4, q_u4)
            cols_u4 = []
            for fm in rm_tm1:
                tbl_p = [eval_anf({fm: 1}, z) & eval_anf(D1_u4, z) for z in range(1 << n_u4)]
                anf_p = anf_from_table_local(tbl_p, n_u4)
                cols_u4.append([anf_p.get(hm, 0) for hm in hi_u4])
            rk_u4 = rank_f2([[cols_u4[c][r] for c in range(len(rm_tm1))] for r in range(len(hi_u4))])
            pred_u4 = 1 << (len(rm_tm1) - 1 - rk_u4)
            assert pred_u4 >= (1 << n_u4)
            act_u4 = 0
            for fbits in range(1 << len(rm_tm1_nz)):
                F_u4 = {rm_tm1_nz[i]: 1 for i in range(len(rm_tm1_nz)) if (fbits >> i) & 1}
                c_off = eval_anf(F_u4, a1Z_u4)
                Fp_tbl = [eval_anf(F_u4, z ^ a1Z_u4) ^ c_off for z in range(1 << n_u4)]
                ph_anf = anf_from_table_local([Fp_tbl[z] & eval_anf(D1_u4, z) for z in range(1 << n_u4)], n_u4)
                is_val = all(m.bit_count() <= t_u4 for m in ph_anf)
                if q_u4 == 4:
                    Fp_anf = anf_from_table_local(Fp_tbl, n_u4)
                    U0_st = phase_gate_mat(0, {1 | (m << 1): 1 for m in F_u4}, q_u4)
                    U2_st = phase_gate_mat(0, {1 | (m << 1): 1 for m in Fp_anf}, q_u4)
                    C0_st = [[v // 2 for v in row] for row in matmul_int(H0_u4, matmul_int(U0_st, H0_u4))]
                    C2_st = [[v // 2 for v in row] for row in matmul_int(H0_u4, matmul_int(U2_st, H0_u4))]
                    U1p_st = matmul_int(C0_st, matmul_int(U1_u4, C2_st))
                    ap_st = next(y for y in range(1 << q_u4) if U1p_st[y][0] != 0)
                    p_tbl = [1 if U1p_st[x ^ ap_st][x] == -1 else 0 for x in range(1 << q_u4)]
                    assert all(m.bit_count() <= t_u4 for m in anf_from_table_local(p_tbl, q_u4)) == is_val
                if is_val:
                    act_u4 += 1
            assert act_u4 == pred_u4
            u4_trials += 1

    # (c) Explicit q=6, r=0, t=4 shifted-product survival witness (deg(F D1) = 5 > 4 yet F(.^e1) D1 == 0)
    q6 = 6
    H0_6 = hadamard_S_mat({0}, q6)
    F6_mask = (1 << 1) | (1 << 2) | (1 << 3)
    D1_6_mask = (1 << 1) | (1 << 4) | (1 << 5)
    assert (F6_mask | D1_6_mask).bit_count() == 5 > 4
    U1_6 = phase_gate_mat(1 << 1, {1 | D1_6_mask: 1}, q6)
    U0p_6 = phase_gate_mat(0, {1 | F6_mask: 1}, q6)
    U2p_6 = phase_gate_mat(0, {1 | (1 << 2) | (1 << 3): 1, 1 | F6_mask: 1}, q6)
    assert matmul_int(U0p_6, matmul_int(H0_6, matmul_int(U1_6, matmul_int(H0_6, U2p_6)))) == matmul_int(
        H0_6, matmul_int(U1_6, H0_6)
    )

    # 2. Tied pair U H_S U at q=3, S={0,1,2} radical-offset witness
    q_rad = 3
    G2_q3 = gen_Gt(q_rad, 2)
    H_all3 = hadamard_S_mat({0, 1, 2}, q_rad)
    tri_anf = {0b011: 1, 0b101: 1, 0b110: 1}
    tri_shifted_anf = {0b011: 1, 0b101: 1, 0b110: 1, 0b001: 1}
    U_a = phase_gate_mat(0, tri_anf, q_rad)
    U_b = phase_gate_mat(0, tri_shifted_anf, q_rad)
    W_a = matmul_int(U_a, matmul_int(H_all3, U_a))
    W_b = matmul_int(U_b, matmul_int(H_all3, U_b))
    cnt_a = sum(1 for _, _, M in G2_q3 if matmul_int(M, matmul_int(H_all3, M)) == W_a)
    cnt_b = sum(1 for _, _, M in G2_q3 if matmul_int(M, matmul_int(H_all3, M)) == W_b)
    assert cnt_a == 2 and cnt_b == 4

    # 3. Exhaustive q=2, t=2 (4,096 pairs)
    G2_q2 = gen_Gt(2, 2)
    H0_2 = hadamard_S_mat({0}, 2)
    H1_2 = hadamard_S_mat({1}, 2)
    H01_2 = hadamard_S_mat({0, 1}, 2)
    for Hmat, exp_sz in [(H0_2, 8), (H01_2, 4)]:
        mp: dict[tuple, int] = {}
        for _, _, M1 in G2_q2:
            for _, _, M2 in G2_q2:
                sig = (
                    tuple(tuple(r) for r in matmul_int(M1, matmul_int(Hmat, M2))),
                    tuple(tuple(r) for r in matmul_int(M1, M2)),
                )
                mp[sig] = mp.get(sig, 0) + 1
        assert set(mp.values()) == {exp_sz}

    mp_sh1: dict[tuple, int] = {}
    mp_sh2: dict[tuple, int] = {}
    for _, _, M1 in G2_q2:
        for _, _, M2 in G2_q2:
            s1 = (
                tuple(tuple(r) for r in matmul_int(M1, matmul_int(H0_2, M2))),
                tuple(tuple(r) for r in matmul_int(M1, matmul_int(H0_2, matmul_int(M1, M2)))),
            )
            s2 = (
                tuple(tuple(r) for r in matmul_int(M1, matmul_int(H01_2, M2))),
                tuple(tuple(r) for r in matmul_int(M1, matmul_int(H01_2, matmul_int(M1, M2)))),
            )
            mp_sh1[s1] = mp_sh1.get(s1, 0) + 1
            mp_sh2[s2] = mp_sh2.get(s2, 0) + 1
    assert set(mp_sh1.values()) == {1} and set(mp_sh2.values()) == {1, 2}

    for H_a, H_b, mode in [(H01_2, None, "pure"), (H0_2, H1_2, "disjoint")]:
        mp_col: dict[tuple, int] = {}
        for _, _, M1 in G2_q2:
            for _, _, M2 in G2_q2:
                w1 = tuple(tuple(r) for r in matmul_int(M1, matmul_int(H_a, M2)))
                w2 = tuple(tuple(r) for r in (matmul_int(M1, M2) if mode == "pure" else matmul_int(M1, matmul_int(H_b, M2))))
                w3 = tuple(tuple(r) for r in matmul_int(M1, matmul_int(H_a, matmul_int(M1, M2))))
                sig = (w1, w2, w3)
                mp_col[sig] = mp_col.get(sig, 0) + 1
        assert set(mp_col.values()) == {1}

    # [U6] 2-word M_3 = {U1 U2, U1 H_S U1 U2} collapse across all 4,096 pairs at q=2, t=2 for all S in 2^{0,1}
    for S_m3 in [set(), {0}, {1}, {0, 1}]:
        H_m3 = hadamard_S_mat(S_m3, 2)
        mp_m3: dict[tuple, int] = {}
        for _, _, M1 in G2_q2:
            for _, _, M2 in G2_q2:
                w2 = matmul_int(M1, M2)
                w3 = matmul_int(M1, matmul_int(H_m3, w2))
                sig = (tuple(tuple(r) for r in w2), tuple(tuple(r) for r in w3))
                mp_m3[sig] = mp_m3.get(sig, 0) + 1
        assert set(mp_m3.values()) == {1}

    # [C15]/[U5] Exhaustive q=3 check of M_4 universal collapse <=> (t=1 or |S1 & S2| <= 1)
    subsets3 = [set(c) for k_s in range(4) for c in itertools.combinations(range(3), k_s)]
    m4_counts: dict[int, int] = {}
    for t_m4 in (1, 2, 3):
        col_cnt = 0
        for S1_m4 in subsets3:
            H1_m4 = hadamard_S_mat(S1_m4, 3)
            for S2_m4 in subsets3:
                H2_m4 = hadamard_S_mat(S2_m4, 3)
                inter = S1_m4 & S2_m4
                if t_m4 == 1 or len(inter) <= 1:
                    col_cnt += 1
                else:
                    i_w, j_w = sorted(inter)[:2]
                    U1_w = phase_gate_mat(0, {(1 << i_w) | (1 << j_w): 1}, 3)
                    U2_w = phase_gate_mat(0, {}, 3)
                    V_w = phase_gate_mat((1 << i_w) | (1 << j_w), {0: 1}, 3)
                    U1p_w = matmul_int(U1_w, phase_gate_mat(0, {0: 1, 1 << i_w: 1, 1 << j_w: 1}, 3))
                    U2p_w = matmul_int(V_w, U2_w)
                    assert U1p_w != U1_w and U2p_w != U2_w
                    assert matmul_int(U1p_w, matmul_int(H1_m4, U2p_w)) == matmul_int(U1_w, matmul_int(H1_m4, U2_w))
                    assert matmul_int(U1p_w, matmul_int(H2_m4, U2p_w)) == matmul_int(U1_w, matmul_int(H2_m4, U2_w))
                    assert matmul_int(U1p_w, matmul_int(H1_m4, matmul_int(U1p_w, U2p_w))) == matmul_int(
                        U1_w, matmul_int(H1_m4, matmul_int(U1_w, U2_w))
                    )
        m4_counts[t_m4] = col_cnt
    assert m4_counts == {1: 64, 2: 54, 3: 54}

    mp_outer: dict[tuple, int] = {}
    for _, _, M1 in G2_q2:
        for _, _, M2 in G2_q2:
            w = tuple(tuple(r) for r in matmul_int(M1, matmul_int(H0_2, matmul_int(M2, matmul_int(H0_2, M1)))))
            mp_outer[w] = mp_outer.get(w, 0) + 1
    assert set(mp_outer.values()) == {64}

    # Regression checks: non-zero R_Z & |c_S|_2, mu=1 t=3 collapse, non-commuting C_L U_2 C_R
    U1_ceA = phase_gate_mat(0, {0b11: 1}, 2)
    U2_ceA = phase_gate_mat(0, {}, 2)
    V_ceA = phase_gate_mat(0b11, {0: 1}, 2)
    H_S_ceA = hadamard_S_mat({0, 1}, 2)
    conj_ceA = [[v // 4 for v in row] for row in matmul_int(H_S_ceA, matmul_int(mat_transpose(V_ceA), H_S_ceA))]
    U1p_ceA = matmul_int(U1_ceA, conj_ceA)
    U2p_ceA = matmul_int(V_ceA, U2_ceA)
    assert U1p_ceA != U1_ceA and U2p_ceA != U2_ceA
    assert matmul_int(U1p_ceA, matmul_int(H_S_ceA, U2p_ceA)) == matmul_int(U1_ceA, matmul_int(H_S_ceA, U2_ceA))
    assert matmul_int(U1p_ceA, matmul_int(H_S_ceA, matmul_int(U1p_ceA, U2p_ceA))) == matmul_int(
        U1_ceA, matmul_int(H_S_ceA, matmul_int(U1_ceA, U2_ceA))
    )

    U1_ceB = phase_gate_mat(0, {0b001: 1, 0b011: 1, 0b101: 1}, 3)
    U2_ceB = phase_gate_mat(0b101, {0b011: 1, 0b100: 1}, 3)
    V_ceB = phase_gate_mat(0b011, {0b100: 1}, 3)
    H_S_ceB = hadamard_S_mat({0, 1}, 3)
    H_Z_ceB = hadamard_S_mat({2}, 3)
    conj_ceB = [[v // 4 for v in row] for row in matmul_int(H_S_ceB, matmul_int(mat_transpose(V_ceB), H_S_ceB))]
    U1p_ceB = matmul_int(U1_ceB, conj_ceB)
    U2p_ceB = matmul_int(V_ceB, U2_ceB)
    assert U1p_ceB != U1_ceB and U2p_ceB != U2_ceB
    assert matmul_int(U1p_ceB, matmul_int(H_S_ceB, U2p_ceB)) == matmul_int(U1_ceB, matmul_int(H_S_ceB, U2_ceB))
    assert matmul_int(U1p_ceB, matmul_int(H_S_ceB, matmul_int(U1p_ceB, U2p_ceB))) == matmul_int(
        U1_ceB, matmul_int(H_S_ceB, matmul_int(U1_ceB, U2_ceB))
    )
    assert matmul_int(U1p_ceB, U2p_ceB) != matmul_int(U1_ceB, U2_ceB)
    assert matmul_int(U1p_ceB, matmul_int(H_Z_ceB, U2p_ceB)) != matmul_int(U1_ceB, matmul_int(H_Z_ceB, U2_ceB))

    H0_q3_mu1 = hadamard_S_mat({0}, 3)
    stab_H0_q3 = []
    masks_Z_q3 = low_weight_masks(2, 2)
    for b0 in (0, 1):
        for c0 in (0, 1):
            for cZ in range(4):
                c_vec = c0 | (cZ << 1)
                for rbits in range(1 << len(masks_Z_q3)):
                    anf_V: dict[int, int] = {}
                    if b0:
                        anf_V[1] = 1
                    for idx_m, msk in enumerate(masks_Z_q3):
                        if (rbits >> idx_m) & 1:
                            anf_V[msk << 1] = anf_V.get(msk << 1, 0) ^ 1
                    anf_V = {k: v for k, v in anf_V.items() if v}
                    V_mat = phase_gate_mat(c_vec, anf_V, 3)
                    H_Vinv_H = [[v // 2 for v in row] for row in matmul_int(H0_q3_mu1, matmul_int(mat_transpose(V_mat), H0_q3_mu1))]
                    stab_H0_q3.append((c_vec == 0 and not anf_V, V_mat, H_Vinv_H))
    assert len(stab_H0_q3) == 256
    masks_3_3 = low_weight_masks(3, 3)
    for _ in range(12):
        U1_t3 = phase_gate_mat(rng.randrange(8), {msk: 1 for msk in masks_3_3 if rng.randrange(2)}, 3)
        U2_t3 = phase_gate_mat(rng.randrange(8), {msk: 1 for msk in masks_3_3 if rng.randrange(2)}, 3)
        W1_t3 = matmul_int(U1_t3, matmul_int(H0_q3_mu1, U2_t3))
        W2_t3 = matmul_int(U1_t3, matmul_int(H0_q3_mu1, matmul_int(U1_t3, U2_t3)))
        hits_mu1 = 0
        for is_id, V_mat, H_Vinv_H in stab_H0_q3:
            U1p = matmul_int(U1_t3, H_Vinv_H)
            U2p = matmul_int(V_mat, U2_t3)
            if matmul_int(U1p, matmul_int(H0_q3_mu1, U2p)) == W1_t3 and matmul_int(
                U1p, matmul_int(H0_q3_mu1, matmul_int(U1p, U2p))
            ) == W2_t3:
                assert is_id
                hits_mu1 += 1
        assert hits_mu1 == 1

    H0_q3_nc = hadamard_S_mat({0}, 3)
    U1_nc = phase_gate_mat(0b001, {0b011: 1, 0b010: 1}, 3)
    U1p_nc = phase_gate_mat(0b010, {0b101: 1, 0b001: 1}, 3)
    U2_nc = phase_gate_mat(0b101, {0b110: 1, 0b011: 1, 0b100: 1}, 3)
    assert matmul_int(U1_nc, U1p_nc) != matmul_int(U1p_nc, U1_nc)
    CL_nc = [[v // 2 for v in row] for row in matmul_int(H0_q3_nc, matmul_int(mat_transpose(U1p_nc), matmul_int(U1_nc, H0_q3_nc)))]
    CR_nc = [[v // 2 for v in row] for row in matmul_int(H0_q3_nc, matmul_int(U1_nc, matmul_int(mat_transpose(U1p_nc), H0_q3_nc)))]
    U2p_bad = matmul_int(CL_nc, matmul_int(U2_nc, CL_nc))
    U2p_good = matmul_int(CL_nc, matmul_int(U2_nc, CR_nc))
    tgt_nc = matmul_int(U1_nc, matmul_int(H0_q3_nc, matmul_int(U2_nc, matmul_int(H0_q3_nc, U1_nc))))
    assert matmul_int(U1p_nc, matmul_int(H0_q3_nc, matmul_int(U2p_bad, matmul_int(H0_q3_nc, U1p_nc)))) != tgt_nc
    assert matmul_int(U1p_nc, matmul_int(H0_q3_nc, matmul_int(U2p_good, matmul_int(H0_q3_nc, U1p_nc)))) == tgt_nc
    a2p_nc = next(y for y in range(8) if U2p_good[y][0] != 0)
    vals_u2p = {}
    for x in range(8):
        assert U2p_good[x ^ a2p_nc][x] in (-1, 1)
        assert sum(abs(U2p_good[y][x]) for y in range(8)) == 1
        vals_u2p[x] = 1 if U2p_good[x ^ a2p_nc][x] == -1 else 0
    anf_u2p = moebius_from_ball(vals_u2p, low_weight_masks(3, 3))
    assert all(m.bit_count() <= 2 for m in anf_u2p)

    # 4. Anchorless tied-library seam-peeling reconstruction (m_lib=4, q=4, t=3)
    q_u, t_u, m_u = 4, 3, 4
    S_u = {0, 1}
    H_u = hadamard_S_mat(S_u, q_u)
    masks_u = low_weight_masks(q_u, t_u)
    lib_gates = []
    for _ in range(m_u):
        aj = rng.randrange(1 << q_u)
        Pj = {msk: 1 for msk in masks_u if rng.randrange(2)}
        lib_gates.append((aj, Pj, phase_gate_mat(aj, Pj, q_u)))

    U0_mat = lib_gates[0][2]
    W0_mat = matmul_int(U0_mat, matmul_int(H_u, U0_mat))
    W0p_mat = matmul_int(W0_mat, matmul_int(H_u, U0_mat))
    W0H = matmul_int(W0_mat, H_u)
    N_u = 1 << q_u
    rec_U0_mat = [[0] * N_u for _ in range(N_u)]
    scale = 1 << (2 * len(S_u))
    for i in range(N_u):
        for j in range(N_u):
            val = sum(W0H[k][i] * W0p_mat[k][j] for k in range(N_u))
            assert val % scale == 0
            rec_U0_mat[i][j] = val // scale
    assert rec_U0_mat == U0_mat

    words_spec = [
        [0, 1, 2],
        [1, 2, 3, 1, 1],
        [0, 2, 3],
        [0, 1, 3],
    ]
    B_mat = [[sum(1 for g in w if g == j) & 1 for j in range(m_u)] for w in words_spec]
    B_inv = solve_left_inverse_f2(B_mat)
    assert matmul_f2(B_inv, B_mat) == [[1 if i == j else 0 for j in range(m_u)] for i in range(m_u)]

    a0_rec = next(y for y in range(N_u) if rec_U0_mat[y][0] != 0)
    P0_rec_vals = {x: (0 if rec_U0_mat[x ^ a0_rec][x] > 0 else 1) for x in range(N_u)}
    P0_rec_anf = moebius_from_ball(P0_rec_vals, low_weight_masks(q_u, q_u))
    assert a0_rec == lib_gates[0][0] and P0_rec_anf == lib_gates[0][1]

    rec_word_shifts = []
    rec_word_anfs = []
    for w in words_spec:
        U_up = [[1 if i == j else 0 for j in range(N_u)] for i in range(N_u)]
        for g_idx in w:
            U_up = matmul_int(lib_gates[g_idx][2], U_up)
        Wp_mat = matmul_int(U_up, matmul_int(H_u, U0_mat))
        K_Wp = dense_weyl_chart(Wp_mat, q_u)

        def K_UH(u: int, x: int) -> int:
            return pm1(P0_rec_vals[x ^ a0_rec] ^ poppar(u & a0_rec)) * K_Wp[u][x ^ a0_rec]

        wS_star = next(wS for wS in range(4) if K_UH(wS, 0) != 0)
        sgn0 = 0 if K_UH(wS_star, 0) > 0 else 1
        Ap = 0
        for r in (0, 1):
            bit_r = ((0 if K_UH(wS_star ^ (1 << r), 1 << r) > 0 else 1) ^ sgn0) ^ ((wS_star >> r) & 1) ^ 1
            if bit_r:
                Ap |= 1 << r
        for r in (2, 3):
            if (0 if K_UH(wS_star ^ (1 << r), 0) > 0 else 1) ^ sgn0:
                Ap |= 1 << r
        Qp_vals: dict[int, int] = {}
        for xZ in (0, 4, 8, 12):
            unchirped = [pm1(poppar(wS & (Ap & 3))) * K_UH(wS, xZ) for wS in range(4)]
            for yS in range(4):
                w_sum = sum(unchirped[wS] * pm1(poppar(wS & yS)) for wS in range(4))
                Qp_vals[yS | xZ] = 0 if w_sum > 0 else 1
        rec_word_shifts.append(Ap)
        rec_word_anfs.append(moebius_from_ball(Qp_vals, masks_u))

    rec_shifts = [0] * m_u
    for j in range(m_u):
        val = 0
        for p in range(m_u):
            if B_inv[j][p]:
                val ^= rec_word_shifts[p]
        rec_shifts[j] = val
    assert rec_shifts == [g[0] for g in lib_gates]

    rec_anfs: list[dict[int, int]] = [{} for _ in range(m_u)]
    for d in range(t_u, -1, -1):
        res_anfs = []
        for p, w in enumerate(words_spec):
            pref_shift = 0
            acc_vals = {x: eval_anf(rec_word_anfs[p], x) for x in range(N_u)}
            for g_idx in w:
                for x in range(N_u):
                    acc_vals[x] ^= eval_anf(rec_anfs[g_idx], x ^ pref_shift)
                pref_shift ^= rec_shifts[g_idx]
            res_anfs.append(moebius_from_ball(acc_vals, masks_u))
        for mask in masks_u:
            if mask.bit_count() != d:
                continue
            for j in range(m_u):
                c_bit = 0
                for p in range(m_u):
                    if B_inv[j][p]:
                        c_bit ^= res_anfs[p].get(mask, 0)
                if c_bit:
                    rec_anfs[j][mask] = 1
    assert rec_anfs == [g[1] for g in lib_gates]

    # [U6] Augmented-rank rectangular peeling (K=5 mixed words with 1 dependent row + pinned U0 r0=1 -> m_lib-r0=3 mixed rows)
    rect_words = [
        [0, 1, 2],
        [1, 2, 3, 1, 1],
        [0, 2, 3],
        [0, 1, 3],
        [0, 1, 2, 0, 2, 3],  # dependent on rows 0 and 2 (parity = [0,1,0,1])
    ]
    aug_rows_all = [[1, 0, 0, 0]] + [[sum(1 for g in w if g == j) & 1 for j in range(m_u)] for w in rect_words]
    assert rank_f2(aug_rows_all) == m_u
    # Greedily select m_lib - r0 = 3 independent mixed rows augmenting pinned U0 ([1,0,0,0])
    sel_basis = [[1, 0, 0, 0]]
    sel_words: list[list[int]] = []
    for w_cand, row_cand in zip(rect_words, aug_rows_all[1:]):
        if rank_f2(sel_basis + [row_cand]) > len(sel_basis):
            sel_basis.append(row_cand)
            sel_words.append(w_cand)
        if len(sel_basis) == m_u:
            break
    assert len(sel_words) == m_u - 1 == 3
    B_aug_inv = solve_left_inverse_f2(sel_basis)
    assert matmul_f2(B_aug_inv, sel_basis) == [[1 if i == j else 0 for j in range(m_u)] for i in range(m_u)]
    aug_shifts = [a0_rec]
    aug_anfs = [P0_rec_anf]
    aug_word_list = [[0]] + sel_words
    for w in sel_words:
        U_up = [[1 if i == j else 0 for j in range(N_u)] for i in range(N_u)]
        for g_idx in w:
            U_up = matmul_int(lib_gates[g_idx][2], U_up)
        Wp_mat = matmul_int(U_up, matmul_int(H_u, U0_mat))
        K_Wp = dense_weyl_chart(Wp_mat, q_u)

        def K_UH_aug(u: int, x: int) -> int:
            return pm1(P0_rec_vals[x ^ a0_rec] ^ poppar(u & a0_rec)) * K_Wp[u][x ^ a0_rec]

        wS_star = next(wS for wS in range(4) if K_UH_aug(wS, 0) != 0)
        sgn0 = 0 if K_UH_aug(wS_star, 0) > 0 else 1
        Ap = 0
        for r_i in (0, 1):
            bit_r = ((0 if K_UH_aug(wS_star ^ (1 << r_i), 1 << r_i) > 0 else 1) ^ sgn0) ^ ((wS_star >> r_i) & 1) ^ 1
            if bit_r:
                Ap |= 1 << r_i
        for r_i in (2, 3):
            if (0 if K_UH_aug(wS_star ^ (1 << r_i), 0) > 0 else 1) ^ sgn0:
                Ap |= 1 << r_i
        Qp_vals: dict[int, int] = {}
        for xZ in (0, 4, 8, 12):
            unchirped = [pm1(poppar(wS & (Ap & 3))) * K_UH_aug(wS, xZ) for wS in range(4)]
            for yS in range(4):
                w_sum = sum(unchirped[wS] * pm1(poppar(wS & yS)) for wS in range(4))
                Qp_vals[yS | xZ] = 0 if w_sum > 0 else 1
        aug_shifts.append(Ap)
        aug_anfs.append(moebius_from_ball(Qp_vals, masks_u))

    rec_shifts_aug = [0] * m_u
    for j in range(m_u):
        val = 0
        for p in range(m_u):
            if B_aug_inv[j][p]:
                val ^= aug_shifts[p]
        rec_shifts_aug[j] = val
    assert rec_shifts_aug == [g[0] for g in lib_gates]

    rec_anfs_aug: list[dict[int, int]] = [{} for _ in range(m_u)]
    for d in range(t_u, -1, -1):
        res_anfs_aug = []
        for p, w in enumerate(aug_word_list):
            pref_shift = 0
            acc_vals = {x: eval_anf(aug_anfs[p], x) for x in range(N_u)}
            for g_idx in w:
                for x in range(N_u):
                    acc_vals[x] ^= eval_anf(rec_anfs_aug[g_idx], x ^ pref_shift)
                pref_shift ^= rec_shifts_aug[g_idx]
            res_anfs_aug.append(moebius_from_ball(acc_vals, masks_u))
        for mask in masks_u:
            if mask.bit_count() != d:
                continue
            for j in range(m_u):
                c_bit = 0
                for p in range(m_u):
                    if B_aug_inv[j][p]:
                        c_bit ^= res_anfs_aug[p].get(mask, 0)
                if c_bit:
                    rec_anfs_aug[j][mask] = 1
    assert rec_anfs_aug == [g[1] for g in lib_gates]

    print(
        f"[PASS] Nonlocal Multi-Seam & Tied Collapse: s=3 full-seam indices {expected_s3_full}, "
        f"q=3 S={{0}} s=3 arbitrary-interior uniform index 16 (quad-quotient fiber 128), "
        f"all-degree s=2 index formula ({u4_trials} q=4,5 trials, q=5 t=3 CCZ 1024/2048->512 classes, q=6 t=4 shifted survival witness), "
        f"q=3 radical-offset tied-pair (2 vs 4), q=2 t=2 all 4,096 pairs (8/4, 1/{{1,2}}, 1, 2-word M3=1, 64), "
        f"q=3 M4 threshold ({m4_counts[1]}/64 at t=1, {m4_counts[2]}/64 at t=2,3), "
        f"R_Z/mu=1(t=3)/non-commuting C_L*U2*C_R regressions, and m_lib=4 q=4 t=3 anchorless square + augmented-rank (K=5->3 mixed rows) seam-peeling."
    )


if __name__ == "__main__":
    main()
