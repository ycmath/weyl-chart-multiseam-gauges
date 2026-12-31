"""Shared exact F_2, Reed-Muller, integer matrix, and symplectic helpers (stdlib only)."""

from __future__ import annotations

import itertools
import math


def poppar(x: int) -> int:
    return x.bit_count() & 1


def pm1(bit: int) -> int:
    return -1 if (bit & 1) else 1


def rm_dim(t: int, q: int) -> int:
    if t < 0:
        return 0
    return sum(math.comb(q, l) for l in range(min(t, q) + 1))


def low_weight_masks(q: int, t: int) -> list[int]:
    if t < 0:
        return []
    masks: list[int] = []
    for w in range(min(t, q) + 1):
        for comb in itertools.combinations(range(q), w):
            m = 0
            for i in comb:
                m |= 1 << i
            masks.append(m)
    return masks


def eval_anf(anf: dict[int, int], x: int) -> int:
    acc = 0
    for mask, bit in anf.items():
        if bit and ((x & mask) == mask):
            acc ^= 1
    return acc


def moebius_from_ball(vals: dict[int, int], masks: list[int]) -> dict[int, int]:
    coeffs: dict[int, int] = {}
    for s in masks:
        acc = 0
        y = s
        while True:
            acc ^= vals[y]
            if y == 0:
                break
            y = (y - 1) & s
        if acc:
            coeffs[s] = 1
    return coeffs


def matmul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            rik = Ai[k]
            if rik:
                Bk = B[k]
                for j in range(n):
                    Ci[j] += rik * Bk[j]
    return C


def mat_transpose(M: list[list[int]]) -> list[list[int]]:
    n = len(M)
    return [[M[j][i] for j in range(n)] for i in range(n)]


def phase_gate_mat(a: int, anf: dict[int, int], q: int) -> list[list[int]]:
    n = 1 << q
    M = [[0] * n for _ in range(n)]
    for x in range(n):
        M[x ^ a][x] = pm1(eval_anf(anf, x))
    return M


def hadamard_S_mat(S: set[int] | list[int], q: int) -> list[list[int]]:
    n = 1 << q
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for r in S:
        bit = 1 << r
        H = [[0] * n for _ in range(n)]
        for x in range(n):
            H[x][x] += -1 if ((x >> r) & 1) else 1
            H[x ^ bit][x] += 1
        M = matmul_int(H, M)
    return M


def dense_weyl_chart(M: list[list[int]], q: int) -> list[list[int]]:
    n = 1 << q
    K = [[0] * n for _ in range(n)]
    for u in range(n):
        for x in range(n):
            s = 0
            for y in range(n):
                s += pm1(poppar(u & y)) * M[y][x]
            K[u][x] = pm1(poppar(u & x)) * s
    return K


def matmul_f2(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    if not A or not B or not B[0]:
        return [[] for _ in range(len(A))]
    rows = len(A)
    inner = len(B)
    cols = len(B[0])
    C = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for k in range(inner):
            if A[i][k]:
                for j in range(cols):
                    C[i][j] ^= B[k][j]
    return C


def transpose_f2(A: list[list[int]]) -> list[list[int]]:
    if not A:
        return []
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def rank_f2(M: list[list[int]]) -> int:
    if not M or not M[0]:
        return 0
    rows = [r[:] for r in M]
    m_rows, n_cols = len(rows), len(rows[0])
    r = 0
    for c in range(n_cols):
        piv = next((i for i in range(r, m_rows) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(m_rows):
            if i != r and rows[i][c]:
                for j in range(c, n_cols):
                    rows[i][j] ^= rows[r][j]
        r += 1
    return r


def inv_f2(M: list[list[int]]) -> list[list[int]]:
    n = len(M)
    A = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c]), None)
        assert piv is not None, "Matrix is singular over F_2"
        A[c], A[piv] = A[piv], A[c]
        for i in range(n):
            if i != c and A[i][c]:
                for j in range(2 * n):
                    A[i][j] ^= A[c][j]
    return [row[n:] for row in A]


def factor_rank_f2(M: list[list[int]]) -> tuple[list[list[int]], list[list[int]], int]:
    """Return P, Q in GL_m(F_2) and r such that P M Q = diag(I_r, 0)."""
    m = len(M)
    A = [row[:] for row in M]
    P = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    Q = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    r = 0
    for _ in range(m):
        piv = None
        for i in range(r, m):
            for j in range(r, m):
                if A[i][j]:
                    piv = (i, j)
                    break
            if piv is not None:
                break
        if piv is None:
            break
        pi, pj = piv
        if pi != r:
            A[r], A[pi] = A[pi], A[r]
            P[r], P[pi] = P[pi], P[r]
        if pj != r:
            for i in range(m):
                A[i][r], A[i][pj] = A[i][pj], A[i][r]
                Q[i][r], Q[i][pj] = Q[i][pj], Q[i][r]
        for i in range(m):
            if i != r and A[i][r]:
                for j in range(m):
                    A[i][j] ^= A[r][j]
                    P[i][j] ^= P[r][j]
        for j in range(m):
            if j != r and A[r][j]:
                for i in range(m):
                    A[i][j] ^= A[i][r]
                    Q[i][j] ^= Q[i][r]
        r += 1
    return P, Q, r


def solve_left_inverse_f2(B: list[list[int]]) -> list[list[int]]:
    """Given k x m matrix B of rank m, return m x k left inverse B^- with B^- B = I_m."""
    k = len(B)
    m = len(B[0])
    A = [B[i][:] + [1 if i == j else 0 for j in range(k)] for i in range(k)]
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, k) if A[i][c]), None)
        assert piv is not None, "Parity matrix lacks full column rank"
        A[r], A[piv] = A[piv], A[r]
        for i in range(k):
            if i != r and A[i][c]:
                for j in range(m + k):
                    A[i][j] ^= A[r][j]
        r += 1
    return [row[m:] for row in A[:m]]


def complete_basis_f2(M: list[list[int]], q: int | None = None) -> list[list[int]]:
    """Given k x q matrix M of rank k, return A in GL_q(F_2) with M A^-1 = [I_k | 0]."""
    if not M:
        if q is None:
            return []
        return [[1 if i == j else 0 for j in range(q)] for i in range(q)]
    q = len(M[0])
    rows = [row[:] for row in M]
    for e in range(q):
        cand = [1 if j == e else 0 for j in range(q)]
        if rank_f2(rows + [cand]) > len(rows):
            rows.append(cand)
        if len(rows) == q:
            break
    assert len(rows) == q and rank_f2(rows) == q
    return rows


def alt_mats(q: int) -> list[list[list[int]]]:
    pairs = [(i, j) for i in range(q) for j in range(i + 1, q)]
    res = []
    for bits in range(1 << len(pairs)):
        M = [[0] * q for _ in range(q)]
        for idx, (i, j) in enumerate(pairs):
            if (bits >> idx) & 1:
                M[i][j] = M[j][i] = 1
        res.append(M)
    return res


def symp_U(M: list[list[int]], q: int) -> list[list[int]]:
    G = [[1 if i == j else 0 for j in range(2 * q)] for i in range(2 * q)]
    for i in range(q):
        for j in range(q):
            G[q + i][j] ^= M[i][j]
    return G


def symp_H(S: set[int] | list[int], q: int) -> list[list[int]]:
    G = [[0] * (2 * q) for _ in range(2 * q)]
    S_set = set(S)
    for i in range(q):
        if i in S_set:
            G[i][q + i] = 1
            G[q + i][i] = 1
        else:
            G[i][i] = 1
            G[q + i][q + i] = 1
    return G


def gen_Gt(q: int, t: int) -> list[tuple[int, dict[int, int], list[list[int]]]]:
    masks = low_weight_masks(q, t)
    n = 1 << q
    out = []
    for a in range(n):
        for bits in range(1 << len(masks)):
            anf = {masks[idx]: 1 for idx in range(len(masks)) if (bits >> idx) & 1}
            out.append((a, anf, phase_gate_mat(a, anf, q)))
    return out


def decompose_mat_gl_sum(M: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    """Constructive decomposition M = C1 ^ C2 with C1, C2 in GL_m(F_2) for m >= 2."""
    m = len(M)
    assert m >= 2
    P, Q, r = factor_rank_f2(M)
    A1 = [[0] * m for _ in range(m)]
    A2 = [[0] * m for _ in range(m)]

    def place(off: int, B1: list[list[int]], B2: list[list[int]]) -> None:
        sz = len(B1)
        for i in range(sz):
            for j in range(sz):
                A1[off + i][off + j] = B1[i][j]
                A2[off + i][off + j] = B2[i][j]

    Z1, Z2 = [[1]], [[1]]
    D1, D2 = [[0, 1], [1, 0]], [[1, 1], [1, 0]]
    B1, B2 = [[1, 1], [1, 0]], [[0, 1], [1, 1]]
    T1, T2 = [[0, 1, 0], [0, 0, 1], [1, 1, 0]], [[1, 1, 0], [0, 1, 1], [1, 1, 1]]

    idx = 0
    if r == 0:
        pass
    elif r == 1:
        place(0, D1, D2)
        idx = 2
    elif r % 2 == 0:
        for _ in range(r // 2):
            place(idx, B1, B2)
            idx += 2
    else:
        for _ in range((r - 3) // 2):
            place(idx, B1, B2)
            idx += 2
        place(idx, T1, T2)
        idx += 3
    while idx < m:
        place(idx, Z1, Z2)
        idx += 1

    P_inv = inv_f2(P)
    Q_inv = inv_f2(Q)
    C1 = matmul_f2(P_inv, matmul_f2(A1, Q_inv))
    C2 = matmul_f2(P_inv, matmul_f2(A2, Q_inv))
    return C1, C2
