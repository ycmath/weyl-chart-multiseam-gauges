#!/usr/bin/env python3
"""Deterministic stdlib-only exact verification: Known-Support Sumset & Minimax Trichotomy."""

from __future__ import annotations

import itertools
import random

from multiseam_common import (
    complete_basis_f2,
    decompose_mat_gl_sum,
    eval_anf,
    inv_f2,
    low_weight_masks,
    matmul_f2,
    matmul_int,
    pm1,
    poppar,
    rank_f2,
    rm_dim,
    transpose_f2,
)


def main() -> None:
    exh_cnt = 0
    for m in (2, 3):
        for bits in range(1 << (m * m)):
            M = [[(bits >> (i * m + j)) & 1 for j in range(m)] for i in range(m)]
            C1, C2 = decompose_mat_gl_sum(M)
            assert rank_f2(C1) == m and rank_f2(C2) == m
            assert [[C1[i][j] ^ C2[i][j] for j in range(m)] for i in range(m)] == M
            exh_cnt += 1
    assert exh_cnt == 528

    rng = random.Random(2026120901)
    large_cnt = 0
    for m in range(4, 13):
        for r in range(m + 1):
            L = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
            R = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
            for _ in range(3 * m):
                i, j = rng.sample(range(m), 2)
                for c in range(m):
                    L[i][c] ^= L[j][c]
                i, j = rng.sample(range(m), 2)
                for row in range(m):
                    R[row][i] ^= R[row][j]
            D = [[1 if (i == j and i < r) else 0 for j in range(m)] for i in range(m)]
            M = matmul_f2(L, matmul_f2(D, R))
            C1, C2 = decompose_mat_gl_sum(M)
            assert rank_f2(C1) == m and rank_f2(C2) == m
            assert [[C1[i][j] ^ C2[i][j] for j in range(m)] for i in range(m)] == M
            large_cnt += 1

    # Non-canonical q=3, k=1 support M u ^ N x = b with L_22 singular (rank 1)
    M_nc = [[1, 0, 0]]
    N_nc = [[0, 0, 1]]
    q_nc, k_nc, _ = 3, 1, 2
    A_L = complete_basis_f2(M_nc)
    A_R = complete_basis_f2(N_nc)
    A_L_inv = inv_f2(A_L)
    A_R_inv = inv_f2(A_R)
    L_nc = matmul_f2(transpose_f2(A_L_inv), A_R_inv)
    L22_T = transpose_f2([row[k_nc:] for row in L_nc[k_nc:]])
    assert L22_T == [[0, 0], [1, 0]] and rank_f2(L22_T) == 1
    u0_nc = [1, 0, 0]

    def vec_mat(mat: list[list[int]], v: list[int]) -> list[int]:
        return [sum(mat[i][j] * v[j] for j in range(len(v))) & 1 for i in range(len(mat))]

    def bits_to_int(v: list[int]) -> int:
        out = 0
        for i, bit in enumerate(v):
            if bit:
                out |= 1 << i
        return out

    def int_to_bits(x: int, width: int) -> list[int]:
        return [(x >> i) & 1 for i in range(width)]

    h_nc = 3
    n_nc = 1 << q_nc
    valid_count = 0
    for cs_bits in range(16):
        C_S = [[(cs_bits >> (i * 2 + j)) & 1 for j in range(2)] for i in range(2)]
        C = [[C_S[i][j] ^ L22_T[i][j] for j in range(2)] for i in range(2)]
        f_anf = {0: 1, 0b011: 1, 0b101: 1}
        g_anf = {0b01: 1, 0b11: 1}
        A_mat = [[1, 0]]
        K = [[0] * n_nc for _ in range(n_nc)]
        for x1 in range(2):
            for x2 in range(4):
                for u2 in range(4):
                    x_tilde = int_to_bits(x1, 1) + int_to_bits(x2, 2)
                    u_tilde = int_to_bits(x1, 1) + int_to_bits(u2, 2)
                    x_vec = vec_mat(A_R_inv, x_tilde)
                    u_vec = [a ^ b for a, b in zip(vec_mat(A_L_inv, u_tilde), u0_nc)]
                    u_int, x_int = bits_to_int(u_vec), bits_to_int(x_vec)
                    x2_b = int_to_bits(x2, 2)
                    u2_b = int_to_bits(u2, 2)
                    val = eval_anf(f_anf, x1 ^ (x2 << 1)) ^ eval_anf(g_anf, u2)
                    val ^= x1 & ((A_mat[0][0] & u2_b[0]) ^ (A_mat[0][1] & u2_b[1]))
                    for r in range(2):
                        for c in range(2):
                            val ^= C_S[r][c] & x2_b[r] & u2_b[c]
                    K[u_int][x_int] = (1 << ((h_nc + k_nc) // 2)) * pm1(val)
        NW = [[0] * n_nc for _ in range(n_nc)]
        for y in range(n_nc):
            for x in range(n_nc):
                NW[y][x] = sum(pm1(poppar(u & (y ^ x))) * K[u][x] for u in range(n_nc))
        NWT_NW = matmul_int([[NW[j][i] for j in range(n_nc)] for i in range(n_nc)], NW)
        expected = [[(n_nc * n_nc * (1 << h_nc)) if i == j else 0 for j in range(n_nc)] for i in range(n_nc)]
        is_orth = NWT_NW == expected
        assert is_orth == (rank_f2(C) == 2)
        if is_orth:
            valid_count += 1
    assert valid_count == 6

    # Exhaustive q=2 trichotomy (k=0 -> D_{2,4}=11 vs all 8,008 10-query sets failing; k=1 -> 6)
    masks_2q = low_weight_masks(4, 2)
    assert len(masks_2q) == 11
    valid_tables: list[list[int]] = []
    gl2 = []
    for cb in range(16):
        Cm = [[(cb >> (2 * i + j)) & 1 for j in range(2)] for i in range(2)]
        if rank_f2(Cm) == 2:
            gl2.append(Cm)
    for f_bits in range(16):
        for g_bits in range(8):
            for Cm in gl2:
                row = []
                for z in range(16):
                    x0, x1, u0, u1 = (z & 1), (z >> 1) & 1, (z >> 2) & 1, (z >> 3) & 1
                    bit = ((f_bits >> 0) & 1) ^ (((f_bits >> 1) & 1) & x0) ^ (((f_bits >> 2) & 1) & x1) ^ (((f_bits >> 3) & 1) & (x0 & x1))
                    bit ^= (((g_bits >> 0) & 1) & u0) ^ (((g_bits >> 1) & 1) & u1) ^ (((g_bits >> 2) & 1) & (u0 & u1))
                    bit ^= (Cm[0][0] & x0 & u0) ^ (Cm[0][1] & x0 & u1) ^ (Cm[1][0] & x1 & u0) ^ (Cm[1][1] & x1 & u1)
                    row.append(bit)
                valid_tables.append(row)
    assert len(valid_tables) == 768

    low_wt_11 = [z for z in range(16) if z.bit_count() <= 2]
    assert len(low_wt_11) == 11
    assert len({tuple(tab[z] for z in low_wt_11) for tab in valid_tables}) == 768

    fail_10 = 0
    for comb in itertools.combinations(range(16), 10):
        sigs = set()
        collided = False
        for tab in valid_tables:
            sig = tuple(tab[z] for z in comb)
            if sig in sigs:
                collided = True
                break
            sigs.add(sig)
        assert collided, f"Unexpected 10-query predetermined set: {comb}"
        fail_10 += 1
    assert fail_10 == 8008

    valid_m1: list[list[int]] = []
    for fgA in range(1 << 6):
        row = []
        for z in range(8):
            x1, x2, u2 = z & 1, (z >> 1) & 1, (z >> 2) & 1
            bit = ((fgA >> 0) & 1) ^ (((fgA >> 1) & 1) & x1) ^ (((fgA >> 2) & 1) & x2) ^ (((fgA >> 3) & 1) & (x1 & x2))
            bit ^= (((fgA >> 4) & 1) & u2) ^ (((fgA >> 5) & 1) & (x1 & u2)) ^ (x2 & u2)
            row.append(bit)
        valid_m1.append(row)
    sched_m1 = [0b000, 0b001, 0b010, 0b011, 0b100, 0b101]
    assert len({tuple(tab[z] for z in sched_m1) for tab in valid_m1}) == 64

    for q_big, k_big in [(8, 0), (8, 3), (8, 6), (8, 7), (8, 8)]:
        m_big = q_big - k_big
        d_total = rm_dim(2, 2 * q_big - k_big)
        if k_big == q_big:
            assert d_total == rm_dim(2, q_big)
        elif k_big == q_big - 1:
            assert rm_dim(2, q_big + 1) - 1 == rm_dim(2, q_big) + q_big
        else:
            pts = low_weight_masks(q_big + m_big, 2)[:-1]
            ev_rows = [[1 if (pt & mask) == mask else 0 for mask in low_weight_masks(q_big + m_big, 2)] for pt in pts]
            assert rank_f2(ev_rows) == d_total - 1

    print(
        f"[PASS] Known-Support Sumset & Minimax: GL_m+GL_m=Mat_m constructive decomposition "
        f"({exh_cnt} exhaustive m=2,3 + {large_cnt} large m=4..12), non-canonical rank(L_22)=1 support "
        f"(valid={valid_count}/16), q=2 fixed schedules (all {fail_10}/8,008 10-query sets fail, "
        f"11-set passes, k=1->6)."
    )


if __name__ == "__main__":
    main()
