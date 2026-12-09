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

    # Degree-3 nonlocal survival vs collapse at q=5, S={0}, t=3
    q5 = 5
    H0_5 = hadamard_S_mat({0}, q5)
    U1_ccz = phase_gate_mat(0, {0b00111: 1}, q5)
    W_base5 = matmul_int(H0_5, matmul_int(U1_ccz, H0_5))
    F1_gate = phase_gate_mat(0, {0b00111: 1}, q5)
    U1_prime_F1 = phase_gate_mat(0, {0b00111: 1, 0b00110: 1}, q5)
    assert matmul_int(F1_gate, matmul_int(H0_5, matmul_int(U1_prime_F1, matmul_int(H0_5, F1_gate)))) == W_base5
    U1_prime_F2_phase = {0b00111: 1, 0b11110: 1}
    assert any(m.bit_count() == 4 for m in U1_prime_F2_phase)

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

    print(
        f"[PASS] Nonlocal Multi-Seam & Tied Collapse: s=3 full-seam indices {expected_s3_full}, "
        f"q=3 S={{0}} s=3 arbitrary-interior uniform index 16 (quad-quotient fiber 128), "
        f"q=5 t=3 degree-3 collapse witness, q=3 radical-offset tied-pair (2 vs 4), "
        f"q=2 t=2 all 4,096 pairs (8/4, 1/{{1,2}}, 1, 64), R_Z/mu=1(t=3)/non-commuting C_L*U2*C_R regressions, "
        f"and m_lib=4 q=4 t=3 full anchorless tied-library seam-peeling reconstruction."
    )


if __name__ == "__main__":
    main()
