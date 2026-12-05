"""Independent check of the rectangle program's weights on the monotone table of MAJ3(MAJ3, MAJ3, MAJ3): rows = 27 minterms,
columns = 27 maximal zeros (their zero sets), a cell's colours = the variables the two share. Weights in units of 1/216 by the
shared set: one variable 16; two inside one block -4; two across two blocks -3; three -6; four 0. Checks: every one-colour
rectangle sums to at most 216, and the total is 3564, so L >= 3564/216 = 16.5."""
from itertools import combinations
blocks = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
terms = []
for b1, b2 in combinations(range(3), 2):
    for p1 in combinations(blocks[b1], 2):
        for p2 in combinations(blocks[b2], 2):
            terms.append(frozenset(p1) | frozenset(p2))
blk = lambda v: v // 3
def weight(S, T):
    I = S & T
    if len(I) == 1: return 16
    if len(I) == 2: return -4 if len({blk(v) for v in I}) == 1 else -3
    if len(I) == 3: return -6
    if len(I) == 4: return 0
    raise ValueError("empty intersection")
W = [[weight(S, T) for T in terms] for S in terms]
total = sum(map(sum, W))
best = 0
for v in range(9):
    rows = [i for i, S in enumerate(terms) if v in S]
    cols = [j for j, T in enumerate(terms) if v in T]
    for mask in range(1, 1 << len(rows)):
        rs = [rows[k] for k in range(len(rows)) if mask >> k & 1]
        s = sum(max(0, sum(W[i][j] for i in rs)) for j in cols)
        best = max(best, s)
print(f"27 x 27 table; colours per cell >= 1: {all(S & T for S in terms for T in terms)}; total {total}; "
      f"largest one-colour rectangle {best}; bound {total}/{best} = {total / best}")
# height one: majority of three, weights 1 off the diagonal and -1/2 on it
t1 = [frozenset(p) for p in combinations(range(3), 2)]
W1 = [[1 if S != T else -0.5 for T in t1] for S in t1]
best1 = 0
for v in range(3):
    rows = [i for i, S in enumerate(t1) if v in S]; cols = [j for j, T in enumerate(t1) if v in T]
    for mask in range(1, 1 << len(rows)):
        rs = [rows[k] for k in range(len(rows)) if mask >> k & 1]
        best1 = max(best1, sum(max(0, sum(W1[i][j] for i in rs)) for j in cols))
print(f"height one: total {sum(map(sum, W1))}, largest rectangle {best1}, bound {sum(map(sum, W1)) / best1}")
